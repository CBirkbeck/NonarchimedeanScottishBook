module

public import LocalPerfectoid.Questions.Q21.TwentyOneBasis
public import LocalPerfectoid.Questions.Q21.TwentyOneBaseChange
public import TauCeti.RingTheory.Huber.ModuleTopology.Pair
import TauCeti.RingTheory.Huber.OpenMapping
public import LocalPerfectoid.Questions.Q21.TwentyOneAnalytic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
import TauCeti.RingTheory.Huber.Restricted.Noetherian

/-!
# Strong noetherianity and sheafiness of the finite levels

Topological finite type for the module topology on the finite free
ramified extension implies strong noetherianity. In particular the
structure presheaf is a sheaf for every choice of integral elements.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Gauss
open TauCeti TauCeti.Huber

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) (c : K) [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)] (i : ℕ)

theorem stronglyNoetherian_D : IsStronglyNoetherian (D p c i) :=
  (topologically_finite_type p c i).isStronglyNoetherian

theorem sheafy_D : IsSheafyRing (D p c i) := by
  have := stronglyNoetherian_D p c i
  exact isSheafyRing_of_isStronglyNoetherian

theorem stablySheafy_D : IsStablySheafyRing (D p c i) := by
  have := stronglyNoetherian_D p c i
  exact isStablySheafyRing_of_isStronglyNoetherian

theorem sheafy_D_pair (P : Pair (D p c i)) : IsSheafyForEveryPresentation P.plus :=
  (sheafy_D p c i).isSheafyForEveryPresentation P.isRingOfIntegralElements

section Pairs

variable [CharP K p] (s : K) (hs : IsUnit s) (he : c = s ^ p)

omit [CompleteSpace K] in
include hs he in
/-- For any choice of plus ring downstairs, the integral closure upstairs
makes the consecutive transition finite étale as a map of Huber pairs. -/
theorem next_pair (S : Pair (D p c i)) :
    ∃ (T : Pair (D p c (i + 1))) (f : S.Hom T),
      f.toRingHom = incl p c i (i + 1) (Nat.le_succ i) ∧ f.IsFiniteEtale := by
  let φ := incl p c i (i + 1) (Nat.le_succ i)
  let := φ.toAlgebra
  obtain ⟨hfin, _, het⟩ := incl_etale p c i (i + 1) (Nat.le_succ i) (level_etale p c i s hs he)
  have hcont : ContinuousSMul (D p c i) (D p c (i + 1)) :=
    continuousSMul_of_algebraMap _ _ (incl_continuous p c i (i + 1) (Nat.le_succ i))
  have : (uniformity (D p c (i + 1))).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  have : IsModuleTopology (D p c i) (D p c (i + 1)) :=
    IsTateRing.isModuleTopology (A := D p c i) (M := D p c (i + 1))
  exact ⟨S.finiteAlgebra _, Pair.finiteAlgebra.algebraHom S _,
    (Pair.finiteAlgebra.algebraHom_toRingHom S _).trans (RingHom.algebraMap_toAlgebra φ),
    Pair.finiteAlgebra.isFiniteEtale_algebraHom S _⟩

include hs he in
/-- Compatible sheafy Huber pairs along the entire tower. The first plus
ring may be prescribed. All finite levels map to the limit ring with its
full subring of power-bounded elements. -/
theorem finite_etale_pairs (S₀ : Pair (D p c 0)) :
    ∃ S : ∀ n, Pair (D p c n), S 0 = S₀ ∧
    (∀ n, IsSheafyForEveryPresentation (S n).plus) ∧
    (∀ n, ∃ f : (S n).Hom (S (n + 1)),
      f.toRingHom = incl p c n (n + 1) (Nat.le_succ n) ∧ f.IsFiniteEtale) ∧
    ∀ n, ∃ g : (S n).Hom (Pair.powerBounded (A p c)), g.toRingHom = inclA p c n := by
  choose T hT using fun n (S : Pair (D p c n)) ↦ next_pair p c n s hs he S
  let S := Nat.rec (motive := fun n ↦ Pair (D p c n)) S₀ T
  refine ⟨S, rfl, fun n ↦ sheafy_D_pair p c n (S n), fun n ↦ hT n (S n), ?_⟩
  intro n
  refine ⟨⟨inclA p c n, inclA_continuous p c n, ?_⟩, rfl⟩
  intro a ha
  rw [Pair.powerBounded_plus, mem_powerBoundedSubring]
  exact ((S n).isRingOfIntegralElements.isPowerBounded_of_mem ha).map_of_isTateRing
    (inclA_continuous p c n).continuousAt

end Pairs
end ScottishTwentyOne.Gauss
